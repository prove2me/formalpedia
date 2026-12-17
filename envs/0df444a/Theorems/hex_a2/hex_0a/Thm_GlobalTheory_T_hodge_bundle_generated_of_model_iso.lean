-- Prove2me | Theorems.hex_a2.hex_0a.Thm_GlobalTheory_T_hodge_bundle_generated_of_model_iso
-- name    : GlobalTheory.T.hodge_bundle_generated_of_model_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:52:46.542624+00:00
-- url     : https://prove2.me/theorems/a20a5ede-0d37-5aca-93d1-fd3cdc7889a1
-- title:
--   T: hodge bundle generated of model iso
-- statement:
--   The T construction uses the hodge bundle generated of model iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeBundleGeneratedOfModelIsoStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeBundleGeneratedOfModelIsoStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundleGeneratedOfModelIso
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_8c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundleGeneratedOfModelIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_bundle_generated_of_model_iso : GlobalTheory.Published.SemiAbelianHomExtension → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (R : Type) [CommRing R] (ω : R →+* c.F) (Y C : Model Xo c ω) (g N : ℕ), IsDedFrac ω → GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega Y.t.G) g → GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega C.t.G) g → IsGenerated (lbPow (hodge C.t.G g) N) → IsGenerated (lbPow (hodge Y.t.G g) N) := by sorry
