-- Prove2me | Theorems.hex_8a.hex_1d.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mul_mem_Sm__0532e7a33d8f
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mul_mem_Sm__0532e7a33d8f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:00:41.804769+00:00
-- url     : https://prove2.me/theorems/8a1d7f55-9b67-50df-9794-405d5959e3f1
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation LV mul mem Sm  0532e7a33d8f: P2 M Positivity Theory Rg Bc B Spectral Accumulation LV mul mem Sm  0532e7a33d8f
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation LV mul mem Sm  0532e7a33d8f construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation LV mul mem Sm  0532e7a33d8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultTendsto.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultTendsto.lean#L18-L28

import Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_5b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoAbsoluteCharacterOneStatement
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mul_mem_Sm__0532e7a33d8f {N : ℕ} {f g : GA E N → ℂ} (hf : f ∈ Sm E N) (hg : g ∈ Sm E N) :
    (fun x => f x * g x) ∈ Sm E N := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«LV».«mul_mem_Sm'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mul_mem_Sm__0532e7a33d8f
