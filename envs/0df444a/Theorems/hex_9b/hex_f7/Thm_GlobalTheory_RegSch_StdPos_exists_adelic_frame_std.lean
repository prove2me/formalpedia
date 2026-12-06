-- Prove2me | Theorems.hex_9b.hex_f7.Thm_GlobalTheory_RegSch_StdPos_exists_adelic_frame_std
-- name    : GlobalTheory.RegSch.StdPos.exists_adelic_frame_std
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:14:58.389479+00:00
-- url     : https://prove2.me/theorems/9bf77855-437c-5e4b-bff4-9215be2e4a2d
-- title:
--   Std Pos: exists adelic frame std
-- statement:
--   The Std Pos construction uses the exists adelic frame std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGoodCompatThree.lean#L247-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGoodCompatThree.lean#L247-L268

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.StdPos
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n r m : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]

theorem GlobalTheory.RegSch.StdPos.exists_adelic_frame_std [IsTotallyReal F] (hn : m + 2 * r = n) {G : Matrix (Fin m) (Fin m) E}
    {X Y : Matrix (Fin n) (Fin r) E} {I : Matrix (Fin n) (Fin m) E} {Q : Matrix (Fin m) (Fin n) E}
    (XX : cT (σ : E →+* E) X * J * X = 0) (YY : cT (σ : E →+* E) Y * J * Y = 0) (YX : cT (σ : E →+* E) Y * J * X = 1)
    (XY : cT (σ : E →+* E) X * J * Y = 1) (IX : cT (σ : E →+* E) I * J * X = 0) (IY : cT (σ : E →+* E) I * J * Y = 0)
    (XI : cT (σ : E →+* E) X * J * I = 0) (YI : cT (σ : E →+* E) Y * J * I = 0) (II : cT (σ : E →+* E) I * J * I = G)
    (QX : Q * X = 0) (QY : Q * Y = 0) (QI : Q * I = 1) (c : GL (Fin m) (AF F ⊗[F] E)) (hc : IsMajorantFrame σ G c)
    {P P' : Matrix (Fin r) (Fin n) (AF F ⊗[F] E)} {Q' : Matrix (Fin m) (Fin n) (AF F ⊗[F] E)}
    (hP : P = (cT (σ : E →+* E) Y * J).map (inclR (F := F) (AF F)))
    (hP' : P' = (cT (σ : E →+* E) X * J).map (inclR (F := F) (AF F))) (hQ' : Q' = Q.map (inclR (F := F) (AF F))) :
    ∃ a : GL (Fin n) (AF F ⊗[F] E), IsMajorantFrame σ J a ∧ ∀ w,
      (cT (sigR _ σ) (a⁻¹).1 * (a⁻¹).1).map (compInf F E w) = (cT (sigR _ σ) P * P +
        (cT (sigR _ σ) Q' * ((cT (sigR _ σ) (c⁻¹).1 * (c⁻¹).1) * Q' : Matrix (Fin m) (Fin n) (AF F ⊗[F] E)) :
          Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) + cT (sigR _ σ) P' * P').map (compInf F E w) := by sorry
