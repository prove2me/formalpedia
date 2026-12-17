-- Prove2me | Theorems.hex_a4.hex_32.Thm_P2M_PositivityTheory_UnitarySelfGeneration_VuOnto_evR_mul__17ab98639e98
-- name    : P2M_PositivityTheory_UnitarySelfGeneration_VuOnto_evR_mul__17ab98639e98
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:31.671121+00:00
-- url     : https://prove2.me/theorems/a432944c-0cc1-5b5d-adc8-ca91e8a7f85b
-- title:
--   P2 M Positivity Theory Unitary Self Generation Vu Onto ev R mul  17ab98639e98: P2 M Positivity Theory Unitary Self Generation Vu Onto ev R mul  17ab98639e98
-- statement:
--   The P2 M Positivity Theory Unitary Self Generation Vu Onto ev R mul  17ab98639e98 construction uses the P2 M Positivity Theory Unitary Self Generation Vu Onto ev R mul  17ab98639e98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuOntoA.lean#L165-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuOntoA.lean#L165-L166

import Definitions.hex_41.hex_a2.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FrequentlyNeZero
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEvenSecEvRNeZero
import Definitions.hex_e1.hex_0a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoA
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt DifferentiableLines
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.VuOnto
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology

theorem P2M_PositivityTheory_UnitarySelfGeneration_VuOnto_evR_mul__17ab98639e98 (f g : Rul Xo c) (y : FrPt Xo c (CAt σ)) : evR Xo c (f * g) y = evR Xo c f y * evR Xo c g y := by sorry

alias «PositivityTheory».«UnitarySelfGeneration».«VuOnto».«evR_mul'» := P2M_PositivityTheory_UnitarySelfGeneration_VuOnto_evR_mul__17ab98639e98
