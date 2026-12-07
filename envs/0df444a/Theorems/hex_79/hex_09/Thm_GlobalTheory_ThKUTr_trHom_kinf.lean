-- Prove2me | Theorems.hex_79.hex_09.Thm_GlobalTheory_ThKUTr_trHom_kinf
-- name    : GlobalTheory.ThKUTr.trHom_kinf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:06:02.657947+00:00
-- url     : https://prove2.me/theorems/79090a73-71d7-5bf5-be0d-e260edbe7eb6
-- title:
--   Th KUTr: tr Hom kinf
-- statement:
--   The Th KUTr construction uses the tr Hom kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDataLocalIdentityInf.lean#L103-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDataLocalIdentityInf.lean#L103-L126

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_b8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmDataStatement
import Definitions.hex_0f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewSpaceDetNeZeroStatement
import Definitions.hex_82.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExistsStatement
import Definitions.hex_9b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanSkewHermitianNormalFormStatement
import Definitions.hex_ed.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleRingInfiniteFiniteSplitStatement
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitaryStatement
import Definitions.hex_04.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormLatticeStatement
import Definitions.hex_fe.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalFormStatement
import Definitions.hex_0f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityInf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {W : Spc F E n} {Φ : AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] Formalism.MainNotions.S.Af F)} {ε : InfinitePlace F → Fin n → Bool}
  {P : InfinitePlace F → (Matrix (Fin n) (Fin n) ℂ)ˣ} {H : Subgroup (GL (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F))}
  (hU : ∀ x, GlobalTheory.ThKUTr.rawT Φ ε P H x ∈ UG (cA σ) (incM F W.J))
include hU

theorem GlobalTheory.ThKUTr.trHom_kinf (B : Base F E) (hΦr : ∀ (u : AF F) z, evI F u = 0 → (Φ z).2 = 0 → u • z = 0)
    (hΦ : ∀ z w, (Φ z).1 w = piInf (B.emb w) z)
    (hθ : ∀ w, ∃ c : ℂ, c ≠ 0 ∧ (P w : Matrix (Fin n) (Fin n) ℂ) * Formalism.REAL.Jm (ε w) = c • (W.θ w * (P w : Matrix (Fin n) (Fin n) ℂ)))
    (k : ∀ v : InfinitePlace F, Formalism.REAL.KG (ε v)) :
    GlobalTheory.ThKUTr.trHom σ W.J Φ ε P H hU (fun v => (k v : Formalism.REAL.UJ (ε v)), 1) ∈ KInf σ W B.emb := by sorry
