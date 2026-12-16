-- Prove2me | Theorems.hex_d5.hex_45.Thm_GlobalTheory_LocM_FJ_IsMultiArc_pos
-- name    : GlobalTheory.LocM.FJ.IsMultiArc.pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:12:20.628831+00:00
-- url     : https://prove2.me/theorems/d545e6bf-0439-50de-92fb-9aface1e2688
-- title:
--   Is Multi Arc: pos
-- statement:
--   The Is Multi Arc construction uses the pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CoeffSpecAlgebraMapOfNeg.lean#L198-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CoeffSpecAlgebraMapOfNeg.lean#L198-L203

import Mathlib
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Definitions.hex_f1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffPowLSOfNotDvd
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_cb.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeffSpecAlgebraMapOfNeg
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : Mdl Y i₀} {F : DVF p} (t : CuspOn Z F) {r : ℕ}
open GlobalTheory.LocM.FJ.IsMultiArc
variable {t} {δ : Fin r → t.Forms} {y : Sp (MultiRing ↥F.K r) ⟶ (Y Z.i).X} {w : Vecs Dw (Y Z.i).t (MultiRing ↥F.K r)}

theorem GlobalTheory.LocM.FJ.IsMultiArc.pos (h : IsMultiArc t δ y w) : 0 < r := by sorry
