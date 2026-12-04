-- Prove2me | Theorems.hex_95.hex_de.Thm_P2M_PositivityTheory_Groth_prod__ses_left_44626557d3ce
-- name    : P2M_PositivityTheory_Groth_prod__ses_left_44626557d3ce
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:41:00.453484+00:00
-- url     : https://prove2.me/theorems/95deb92d-da74-5b28-8134-03da51b26ccd
-- title:
--   P2 M Positivity Theory Groth prod  ses left 44626557d3ce: P2 M Positivity Theory Groth prod  ses left 44626557d3ce
-- statement:
--   The P2 M Positivity Theory Groth prod  ses left 44626557d3ce construction uses the P2 M Positivity Theory Groth prod  ses left 44626557d3ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L221-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L221-L237

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_d7.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}

theorem P2M_PositivityTheory_Groth_prod__ses_left_44626557d3ce {A B C W : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup W] [Module ℂ W]
    {α : Representation ℂ (GL (Fin r) k) A} {β : Representation ℂ (GL (Fin r) k) B}
    {γ : Representation ℂ (GL (Fin r) k) C} (ρ : Representation ℂ (GL (Fin t) k) W)
    (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ) (hi : Function.Injective i)
    (hq : Function.Surjective q) (he : Function.Exact i q) (hβ : IsSmooth β) (hρ : IsSmooth ρ) :
    ∃ (I : (prod₂ α ρ).IntertwiningMap (prod₂ β ρ)) (Q : (prod₂ β ρ).IntertwiningMap (prod₂ γ ρ)),
      Function.Injective I ∧ Function.Surjective Q ∧ Function.Exact I Q := by sorry

alias «PositivityTheory».«Groth».«prod₂_ses_left» := P2M_PositivityTheory_Groth_prod__ses_left_44626557d3ce
