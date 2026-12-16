-- Prove2me | Theorems.hex_82.hex_09.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mult_node
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.LV.mult_node
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:32:13.571508+00:00
-- url     : https://prove2.me/theorems/8209fb22-429e-578d-b795-c1f2a2f8c5e9
-- title:
--   LV: mult node
-- statement:
--   The LV construction uses the mult node property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultTendsto.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultTendsto.lean#L39-L43

import Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_5b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoAbsoluteCharacterOneStatement
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.LV.mult_node {r s : ℕ} (t₁ : Tr E r) (t₂ : Tr E s) (γ : ℕ → ℂ) (u : BlockIx (r + s) r → Ad E)
    (m : GA E r × GA E s) (k : Kinf E (r + s)) {c : GL (Fin (r + s)) (Af E)} (hc : c ∈ Cint E (r + s)) :
    mult (Tr.node t₁ t₂) γ (unip u * lev (Ad E) r s m * InducedTensorMap.cf (r + s) k c) =
      mult t₁ γ m.1 * mult t₂ (fun i => γ (i + t₁.twists.length)) m.2 := by sorry
