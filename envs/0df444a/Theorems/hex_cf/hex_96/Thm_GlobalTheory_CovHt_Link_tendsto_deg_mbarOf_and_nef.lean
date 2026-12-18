-- Prove2me | Theorems.hex_cf.hex_96.Thm_GlobalTheory_CovHt_Link_tendsto_deg_mbarOf_and_nef
-- name    : GlobalTheory.CovHt.Link.tendsto_deg_mbarOf_and_nef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:31:28.059078+00:00
-- url     : https://prove2.me/theorems/cf96c84d-19f4-5c67-b815-2ae196674031
-- title:
--   Link: tendsto deg mbar Of and nef
-- statement:
--   The Link construction uses the tendsto deg mbar Of and nef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L196-L199

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_81.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersection
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.tendsto_deg_mbarOf_and_nef : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (L : CmList A) (x : ToroidalCompactificationData s) (P : Mean4O.PolOf x Φ) (B : ℝ) (u : AllWt.Weight S.Dw) (k : s.Comp), Tendsto (fun r : ℚ => (mbarOf P B (wtR L u) r k).deg) (𝓝[>] 0) (𝓝 ((Φ.C k).Y.inter fun _ => (Φ.C k).Lw u : ℝ)) ∧ ((∀ᶠ r : ℚ in 𝓝[>] 0, (Φ.C k).Y.nef (mbarOf P B (wtR L u) r k).D) → (Φ.C k).Y.nef ((Φ.C k).Lw u)) := by sorry
