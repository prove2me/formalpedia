-- Prove2me | Theorems.hex_a6.hex_93.Thm_P2M_GlobalTheory_DSProj_isKC_Eab__bd52fbca0e52
-- name    : P2M_GlobalTheory_DSProj_isKC_Eab__bd52fbca0e52
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:17.179018+00:00
-- url     : https://prove2.me/theorems/a693768a-c456-5ef4-abb8-ed22575f9dfb
-- title:
--   P2 M Global Theory DSProj is KC Eab  bd52fbca0e52: P2 M Global Theory DSProj is KC Eab  bd52fbca0e52
-- statement:
--   The P2 M Global Theory DSProj is KC Eab  bd52fbca0e52 construction uses the P2 M Global Theory DSProj is KC Eab  bd52fbca0e52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L25-L32

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarJacLeExpStatement
import Definitions.hex_66.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix MeasureTheory
open GlobalTheory GlobalTheory.DSProj
variable {p q : ℕ}

theorem P2M_GlobalTheory_DSProj_isKC_Eab__bd52fbca0e52 {a b : Ix p q} (h : sameBlock a b) : IsKC (Eab a b) := by sorry

alias «GlobalTheory».«DSProj».«isKC_Eab'» := P2M_GlobalTheory_DSProj_isKC_Eab__bd52fbca0e52
