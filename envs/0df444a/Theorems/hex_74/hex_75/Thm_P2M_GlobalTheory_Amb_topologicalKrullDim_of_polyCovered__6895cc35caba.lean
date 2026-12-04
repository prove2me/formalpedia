-- Prove2me | Theorems.hex_74.hex_75.Thm_P2M_GlobalTheory_Amb_topologicalKrullDim_of_polyCovered__6895cc35caba
-- name    : P2M_GlobalTheory_Amb_topologicalKrullDim_of_polyCovered__6895cc35caba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:44:25.98843+00:00
-- url     : https://prove2.me/theorems/74758af1-75d5-56b1-8b56-d28ca86873a5
-- title:
--   P2 M Global Theory Amb topological Krull Dim of poly Covered  6895cc35caba: P2 M Global Theory Amb topological Krull Dim of poly Covered  6895cc35caba
-- statement:
--   The P2 M Global Theory Amb topological Krull Dim of poly Covered  6895cc35caba construction uses the P2 M Global Theory Amb topological Krull Dim of poly Covered  6895cc35caba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L28-L58

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]

theorem P2M_GlobalTheory_Amb_topologicalKrullDim_of_polyCovered__6895cc35caba [IsDomain k] [IsNoetherianRing k] (hk : ringKrullDim k = 1)
    {X : Scheme.{0}} (f : X ⟶ Sp k) (d : ℕ) (h : PolyCovered f d) : topologicalKrullDim X = (d + 1 : ℕ) := by sorry

alias «GlobalTheory».«Amb».«topologicalKrullDim_of_polyCovered'» := P2M_GlobalTheory_Amb_topologicalKrullDim_of_polyCovered__6895cc35caba
