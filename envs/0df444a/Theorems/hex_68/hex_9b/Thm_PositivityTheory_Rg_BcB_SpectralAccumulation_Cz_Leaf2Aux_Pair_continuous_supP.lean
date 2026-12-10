-- Prove2me | Theorems.hex_68.hex_9b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Pair_continuous_supP
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair.continuous_supP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:34:17.664473+00:00
-- url     : https://prove2.me/theorems/689b63c3-0d44-5e20-b327-48c0950c3396
-- title:
--   Pair: continuous sup P
-- statement:
--   The Pair construction uses the continuous sup P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/IntegrableDescendSupP.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/IntegrableDescendSupP.lean#L51-L54

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_c3.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_IntegrableDescendSupP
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
open NumberField MeasureTheory ComplexConjugate Filter Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
omit [IsTotallyComplex E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair.continuous_supP {K : Set (GA E N)} (hK : IsCompact K) {f g : GA E N → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (supP K f g) := by sorry
