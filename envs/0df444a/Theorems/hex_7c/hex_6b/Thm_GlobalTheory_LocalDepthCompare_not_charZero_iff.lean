-- Prove2me | Theorems.hex_7c.hex_6b.Thm_GlobalTheory_LocalDepthCompare_not_charZero_iff
-- name    : GlobalTheory.LocalDepthCompare.not_charZero_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:59:56.810055+00:00
-- url     : https://prove2.me/theorems/7c6b4d23-d5fb-4106-8459-f521a17160a9
-- title:
--   Local Depth Compare: not char Zero iff
-- statement:
--   The Local Depth Compare construction uses the not char Zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsOverLaOfNotCharZero.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsOverLaOfNotCharZero.lean#L35-L44

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOverLaOfNotCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS)
open Formalism.L2.Pj
open GlobalTheory GlobalTheory.LocalDepthCompare
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']

theorem GlobalTheory.LocalDepthCompare.not_charZero_iff : ¬ CharZero (ResidueField V) ↔ ∃ n : ℕ, n ≠ 0 ∧ (n : V) ∈ maximalIdeal V := by sorry
