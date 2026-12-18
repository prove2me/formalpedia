-- Prove2me | Theorems.hex_cb.hex_8c.Thm_GlobalTheory_UPoinc_ker_eq_bot_of_charZero
-- name    : GlobalTheory.UPoinc.ker_eq_bot_of_charZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:48:21.253526+00:00
-- url     : https://prove2.me/theorems/cb8ca67a-196d-5bf3-8b30-6f3fedbba005
-- title:
--   UPoinc: ker eq bot of char Zero
-- statement:
--   The UPoinc construction uses the ker eq bot of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenCompactificationGenericSubsetModuli.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenCompactificationGenericSubsetModuli.lean#L14-L23

import Mathlib
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_69.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactificationGenericSubsetModuli
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc

theorem GlobalTheory.UPoinc.ker_eq_bot_of_charZero {o K : Type} [CommRing o] [IsDedekindDomain o] [Algebra.FiniteType ℤ o] [Field K]
    [CharZero K] (φ : o →+* K) : RingHom.ker φ = ⊥ := by sorry
