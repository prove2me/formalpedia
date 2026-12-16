-- Prove2me | Theorems.hex_ba.hex_77.Thm_GlobalTheory_FlagMod_FieldFlag_Glue_initSpan_comp_equiv
-- name    : GlobalTheory.FlagMod.FieldFlag.Glue.initSpan_comp_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:44:33.060489+00:00
-- url     : https://prove2.me/theorems/ba776018-7b5b-509b-95a5-66ea1b57a68c
-- title:
--   Glue: init Span comp equiv
-- statement:
--   The Glue construction uses the init Span comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundlePointCarryingOfLocal.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundlePointCarryingOfLocal.lean#L130-L135

import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundlePointCarryingOfLocal
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag GlobalTheory.FlagMod.FieldFlag.Glue
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.FlagMod.FieldFlag.Glue.initSpan_comp_equiv {R N N' : Type} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    {m : ℕ} (V : N ≃ₗ[R] N') (w : Fin m → N) (j : ℕ) :
    initSpan R (fun a => V (w a)) j = (initSpan R w j).map (V : N →ₗ[R] N') := by sorry
