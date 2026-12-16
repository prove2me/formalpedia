-- Prove2me | Theorems.hex_8e.hex_12.Thm_GlobalTheory_LocM_FJ_eq_of_flagAt
-- name    : GlobalTheory.LocM.FJ.eq_of_flagAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:46:54.806625+00:00
-- url     : https://prove2.me/theorems/8e122068-1737-5a8e-a356-60ddbceb6b94
-- title:
--   FJ: eq of flag At
-- statement:
--   The FJ construction uses the eq of flag At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPtOfFlagAt.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPtOfFlagAt.lean#L34-L39

import Mathlib
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPtOfFlagAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ

theorem GlobalTheory.LocM.FJ.eq_of_flagAt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : Mdl Y i₀) (k : Type) [Field k] (x x' : Sp k ⟶ Z.X) (v : Vecs Dw (Y Z.i).t k), x ≫ Z.π = x' ≫ Z.π → Z.FlagAt x v → Z.FlagAt x' v → x = x' := by sorry
