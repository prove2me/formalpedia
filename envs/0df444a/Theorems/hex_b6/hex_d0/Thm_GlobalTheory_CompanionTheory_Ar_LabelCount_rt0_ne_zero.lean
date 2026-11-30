-- Prove2me | Theorems.hex_b6.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_LabelCount_rt0_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.LabelCount.rt0_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:21.093976+00:00
-- url     : https://prove2.me/theorems/b6d0904c-96eb-5340-b42d-9c2503b7883d
-- title:
--   Label Count: rt0 ne zero
-- statement:
--   The Label Count construction uses the rt0 ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FinrankFiniteFlatTorsionSubschemeEqCardPoints.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FinrankFiniteFlatTorsionSubschemeEqCardPoints.lean#L19-L24

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LabelCount
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}

theorem GlobalTheory.CompanionTheory.Ar.LabelCount.rt0_ne_zero (H : Host E) : H.rt0 ≠ 0 := by sorry
