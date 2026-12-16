-- Prove2me | Theorems.hex_57.hex_15.Thm_PositivityTheory_Rg_BcB_F_F5_Bo_GlobalFixedVectorsAlt_fixAt_locGL
-- name    : PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt.fixAt_locGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:42.630335+00:00
-- url     : https://prove2.me/theorems/57158227-749c-5767-a7c6-82da93e73027
-- title:
--   Global Fixed Vectors Alt: fix At loc GL
-- statement:
--   The Global Fixed Vectors Alt construction uses the fix At loc GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/GlobFix.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/GlobFix.lean#L92-L98

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_50.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EventuallySatV
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsIrreducibleIff
import Definitions.hex_09.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_GlobFix
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.LocEx
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo
open PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt.fixAt_locGL {Kf : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin N) (w.adicCompletion E))}
    {u w : HeightOneSpectrum (𝓞 E)} (h : u ≠ w) {χ : Sm E N} (hχ : FixAt Kf u χ)
    (g : GL (Fin N) (w.adicCompletion E)) : FixAt Kf u (finRep E N (locGL E N w g) χ) := by sorry
