-- Prove2me | Theorems.hex_95.hex_d8.Thm_GlobalTheory_FlagMod_FieldFlag_exists_embK_ne
-- name    : GlobalTheory.FlagMod.FieldFlag.exists_embK_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:12:45.025038+00:00
-- url     : https://prove2.me/theorems/95d89738-8f18-52cd-92b8-02f946046a0c
-- title:
--   Field Flag: exists emb K ne
-- statement:
--   The Field Flag construction uses the exists emb K ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbundleFrameAffineAtlasIsFlagFrameCover.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbundleFrameAffineAtlasIsFlagFrameCover.lean#L13-L18

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbundleFrameAffineAtlasIsFlagFrameCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.FlagMod.FieldFlag.exists_embK_ne {σ σ' : E →+* ℂ} (h : σ ≠ σ') : ∃ a : 𝓞 E, embK c σ a ≠ embK c σ' a := by sorry
