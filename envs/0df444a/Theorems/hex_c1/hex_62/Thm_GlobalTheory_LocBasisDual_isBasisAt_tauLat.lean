-- Prove2me | Theorems.hex_c1.hex_62.Thm_GlobalTheory_LocBasisDual_isBasisAt_tauLat
-- name    : GlobalTheory.LocBasisDual.isBasisAt_tauLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:24:49.166458+00:00
-- url     : https://prove2.me/theorems/c162131e-c9f6-5497-bbc1-8e41a80e696d
-- title:
--   Loc Basis Dual: is Basis At tau Lat
-- statement:
--   The Loc Basis Dual construction uses the is Basis At tau Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalBasisDualBasisEmbeddedLattice.lean#L31-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalBasisDualBasisEmbeddedLattice.lean#L31-L72

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalBasisDualBasisEmbeddedLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocBasisDual
open Formalism.HermitianLatticesTheory Formalism.UG Formalism.L2.Forms
open scoped Matrix

theorem GlobalTheory.LocBasisDual.isBasisAt_tauLat {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} {n : ℕ}
    (emb : ι → E →+* K) (τ : ι) (w : HeightOneSpectrum (𝓞 K)) {l : ℕ} (hl : l.Prime)
    (hlw : ((l : ℕ) : 𝓞 K) ∈ w.asIdeal) (M : Submodule (𝓞 E) (Fin n → E)) (B : GL (Fin n) E)
    (hB : IsLocBasis l (M : Set (Fin n → E)) B) : IsBasisAt w (tauLat emb τ M) (bc (emb τ) B) := by sorry
