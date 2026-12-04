-- Prove2me | Theorems.hex_a6.hex_f1.Thm_GlobalTheory_LvT_Built_ValLat_valIn_iff
-- name    : GlobalTheory.LvT.Built.ValLat.valIn_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:45:23.895281+00:00
-- url     : https://prove2.me/theorems/a6f12363-aa96-596d-8bfd-7ad2da796d64
-- title:
--   Val Lat: val In iff
-- statement:
--   The Val Lat construction uses the val In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsCoordinatesValueLatticesEqWeylLattices.lean#L311-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsCoordinatesValueLatticesEqWeylLattices.lean#L311-L324

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
include R

theorem GlobalTheory.LvT.Built.ValLat.valIn_iff (w : D.what₂.places.Pl) (L : (B.I.S i).Cl → Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E))
    (W : M.Pt → Set M.Val) (hW : ∀ c y, y ∈ W (R.pt c.1 ((B.I.S i).rep c)) ↔ y ∈ wl M w (L c)) (φ : Fn B.ch i) :
    (∀ c, ∃ F ∈ B.valAt w i (L c), φ c = B.ev i F) ↔ M.ValIn W φ := by sorry
