-- Prove2me | Theorems.hex_4f.hex_0f.Thm_P2M_PositivityTheory_RgGu_NR_SomeRed_intw__34dea2995857
-- name    : P2M_PositivityTheory_RgGu_NR_SomeRed_intw__34dea2995857
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:04:44.85111+00:00
-- url     : https://prove2.me/theorems/4f0fb3d1-be31-5eee-a42a-682899574db1
-- title:
--   P2 M Positivity Theory Rg Gu NR Some Red intw  34dea2995857: P2 M Positivity Theory Rg Gu NR Some Red intw  34dea2995857
-- statement:
--   The P2 M Positivity Theory Rg Gu NR Some Red intw  34dea2995857 construction uses the P2 M Positivity Theory Rg Gu NR Some Red intw  34dea2995857 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SomeRed.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SomeRed.lean#L24-L26

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_07.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SomeRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open PositivityTheory.RgGu.NR.SomeRed
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_PositivityTheory_RgGu_NR_SomeRed_intw__34dea2995857 {π : Representation ℂ G V} {σ : Representation ℂ G W} (E : π.Equiv σ) (g : G) (v : V) :
    E.toIntertwiningMap.toLinearMap (π g v) = σ g (E.toIntertwiningMap.toLinearMap v) := by sorry

alias «PositivityTheory».«RgGu».«NR».«SomeRed».«intw'» := P2M_PositivityTheory_RgGu_NR_SomeRed_intw__34dea2995857
