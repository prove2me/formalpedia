-- Prove2me | Theorems.hex_55.hex_91.Thm_GlobalTheory_AmpleKaehler_pullW_isConj
-- name    : GlobalTheory.AmpleKaehler.pullW_isConj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:50:59.281857+00:00
-- url     : https://prove2.me/theorems/5591c5ac-dc52-53dc-afa4-51a1e88a6971
-- title:
--   Ample Kaehler: pull W is Conj
-- statement:
--   The Ample Kaehler construction uses the pull W is Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullWIsConj.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullWIsConj.lean#L27-L34

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullWIsConj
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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open GlobalTheory GlobalTheory.AmpleKaehler
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable (Z : TrueGeo.Model Y) (L : HermLB Z.p)

theorem GlobalTheory.AmpleKaehler.pullW_isConj (σ σ' : F →+* ℂ) : (pullW Z L σ').IsConj (pullW Z L σ) := by sorry
