-- Prove2me | Theorems.hex_d5.hex_9b.Thm_GlobalTheory_LargePkg_pkg_of_supply
-- name    : GlobalTheory.LargePkg.pkg_of_supply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:08:35.834314+00:00
-- url     : https://prove2.me/theorems/d59b9c91-f4d0-5db0-b4d9-fc3f88b321ac
-- title:
--   Large Pkg: pkg of supply
-- statement:
--   The Large Pkg construction uses the pkg of supply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LargePrimeDepthDataExistsAtPointsProof.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LargePrimeDepthDataExistsAtPointsProof.lean#L33-L54

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupplyExtend
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabellingInertFrobeniusNotConjStatement
import Definitions.hex_d0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeFrobeniusOrbitsLabelAtSplitPrimeStatement
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowDataSuppliedAtPairsOfPlacesStatement
import Definitions.hex_69.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximalStatement
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlaceStatement
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramifiedStatement
import Definitions.hex_76.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimeDepthDataExistsAtPointsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.LargePkg

theorem GlobalTheory.LargePkg.pkg_of_supply (P : RF.Par) (l : ℕ) {C : Type} [Field C] (V : VF C) (hV : V.l = l) (Z : Finset P.Pl)
    (hZ : RF.IsReps P Z) (hw : ∀ z, 0 ≤ P.w z) (big : P.Pl → Fin 2 → ZMod P.d → Prop)
    (rk : P.Pl → Fin 2 → ZMod P.d → ℕ) (b : P.Pl → Fin 2 → ZMod P.d → ℕ → ℕ) (K s nW : ℕ) (ν : ℝ)
    (hK : ∀ z g a, rk z g a ≤ K) (hb : ∀ z g a i j, i ≤ j → j < rk z g a → b z g a j ≤ b z g a i)
    (h0 : ∀ z g a, 0 < rk z g a → b z g a 0 ≤ s * (l - 1)) (hrows : 2 * K * s * Z.card ≤ nW)
    (hS : Supply V P.d P.Pl Z (P.k - 1) P.m big rk (fun z g a => gap (rk z g a) (b z g a)) nW ν) :
    ∃ Pk : RF.PkgZero P l, Pk.ν = ν := by sorry
