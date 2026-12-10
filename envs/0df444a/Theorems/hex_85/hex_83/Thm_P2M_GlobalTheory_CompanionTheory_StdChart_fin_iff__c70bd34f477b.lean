-- Prove2me | Theorems.hex_85.hex_83.Thm_P2M_GlobalTheory_CompanionTheory_StdChart_fin_iff__c70bd34f477b
-- name    : P2M_GlobalTheory_CompanionTheory_StdChart_fin_iff__c70bd34f477b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:02:01.085+00:00
-- url     : https://prove2.me/theorems/8583f82c-741a-540c-a72d-17cf9efad20d
-- title:
--   P2 M Global Theory Companion Theory Std Chart fin iff  c70bd34f477b: P2 M Global Theory Companion Theory Std Chart fin iff  c70bd34f477b
-- statement:
--   The P2 M Global Theory Companion Theory Std Chart fin iff  c70bd34f477b construction uses the P2 M Global Theory Companion Theory Std Chart fin iff  c70bd34f477b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L47-L59

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_StdChart_fin_iff__c70bd34f477b (hD : Dict) (σ : E →ₐ[F] E) (χ : (AF F ⊗[F] E)ˣ →* Circle) {N : ℕ} (J : Matrix (Fin N) (Fin N) E)
    (g : GAd σ J) :
    (∀ v, proj σ J v g ∈ stabLoc σ J (stdLattice E N) v) ↔
    ∀ r c, (matHom _ σ J g).1 r c ∈ (adCM σ χ).O ∧ ((matHom _ σ J g)⁻¹ : GL _ _).1 r c ∈ (adCM σ χ).O := by sorry

alias «GlobalTheory».«CompanionTheory».«StdChart».«fin_iff'» := P2M_GlobalTheory_CompanionTheory_StdChart_fin_iff__c70bd34f477b
