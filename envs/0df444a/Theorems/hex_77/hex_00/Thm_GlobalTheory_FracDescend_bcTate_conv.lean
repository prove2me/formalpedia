-- Prove2me | Theorems.hex_77.hex_00.Thm_GlobalTheory_FracDescend_bcTate_conv
-- name    : GlobalTheory.FracDescend.bcTate_conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:33:45.806212+00:00
-- url     : https://prove2.me/theorems/770054b9-390f-5628-ade6-520e9b97a2f9
-- title:
--   Frac Descend: bc Tate conv
-- statement:
--   The Frac Descend construction uses the bc Tate conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleExtensionOfGeneric.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleExtensionOfGeneric.lean#L18-L23

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleExtensionOfGeneric
import Theorems.hex_2c.hex_0f.Thm_GlobalTheory_Mean4O_TiePs_conv
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FracDescend
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem GlobalTheory.FracDescend.bcTate_conv (G : PDivGroup p R) (t : G.Tate) (n : ℕ) :
    (toBaseChange R K (G.A n)).pts K (fun _ => rfl) ((bcTate K t).conv n) =
      ptsPush (G.A n) (Algebra.ofId R K) (t.conv n) := by sorry
