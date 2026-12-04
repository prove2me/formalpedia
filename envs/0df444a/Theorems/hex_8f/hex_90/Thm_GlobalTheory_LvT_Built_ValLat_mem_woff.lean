-- Prove2me | Theorems.hex_8f.hex_90.Thm_GlobalTheory_LvT_Built_ValLat_mem_woff
-- name    : GlobalTheory.LvT.Built.ValLat.mem_woff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:09:10.147408+00:00
-- url     : https://prove2.me/theorems/8f9061a2-dc93-5f83-a1ef-734e668fa568
-- title:
--   Val Lat: mem woff
-- statement:
--   The Val Lat construction uses the mem woff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsCoordinatesValueLatticesEqWeylLattices.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsCoordinatesValueLatticesEqWeylLattices.lean#L107-L110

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

theorem GlobalTheory.LvT.Built.ValLat.mem_woff (w : D.what₂.places.Pl) (z : M.Z) (y : M.Val) : y ∈ woff R w z ↔
    ∀ (g : M.G) (b) (d : (B.I.S i).D b), (g • R.pt b d).1 = z → M.act g⁻¹ y ∈ wl M w ((B.I.S i).Lsh b d) := by sorry
