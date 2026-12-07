-- Prove2me | Theorems.hex_b4.hex_6c.Thm_P2M_PositivityTheory_Rg_BcB_CG_PAut_typeW__86555bbb470f
-- name    : P2M_PositivityTheory_Rg_BcB_CG_PAut_typeW__86555bbb470f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:49:09.412165+00:00
-- url     : https://prove2.me/theorems/b46c538d-0467-5607-b2d9-c5d45ef5b4f5
-- title:
--   P2 M Positivity Theory Rg Bc B CG PAut type W  86555bbb470f: P2 M Positivity Theory Rg Bc B CG PAut type W  86555bbb470f
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG PAut type W  86555bbb470f construction uses the P2 M Positivity Theory Rg Bc B CG PAut type W  86555bbb470f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PFinInvMulInfGL.lean#L342-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PFinInvMulInfGL.lean#L342-L360

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_PAut_typeW__86555bbb470f {K₁ : Subgroup (GL (Fin a) (Af E))} {K₂ : Subgroup (GL (Fin b) (Af E))}
    {W₁ : Submodule ℂ (Kinf E a → ℂ)} {W₂ : Submodule ℂ (Kinf E b → ℂ)} {F : H E a b → ℂ}
    (hF : TypeH K₁ K₂ W₁ W₂ F) (m₁ : GA E a) (z : GA E b) :
    (fun k : Kinf E b => F (m₁, z * infGL E b (Unitary.toUnits k))) ∈ W₂ := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«PAut».«typeW₂» := P2M_PositivityTheory_Rg_BcB_CG_PAut_typeW__86555bbb470f
