-- Prove2me | Theorems.hex_63.hex_dd.Thm_GlobalTheory_LvT_ValEq_mov_mem
-- name    : GlobalTheory.LvT.ValEq.mov_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:42:21.383677+00:00
-- url     : https://prove2.me/theorems/63dd0109-b3d9-5a4b-871e-1c7b5b7a780f
-- title:
--   Val Eq: mov mem
-- statement:
--   The Val Eq construction uses the mov mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L312-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L312-L339

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} {X : Ch D u} {i : ℕ} {M : PtModel X i} (Co : M.Coord)

theorem GlobalTheory.LvT.ValEq.mov_mem (w : D.what₂.places.Pl) (hw : OverT X w) (k : ∀ v, GL (Fin (D.R.N i)) (M.Lc v).K)
    (hk : ∀ v x, Matrix.mulVec (k v : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) (M.Lc v).K) x ∈ (M.Lc v).std (D.R.N i) ↔
      x ∈ (M.Lc v).std (D.R.N i))
    (z : MvPolynomial (D.what₂.Tau × Fin (D.R.N i) × Fin (D.R.N i)) ℂ) (hz : z ∈ IntSpan D w (X.fm.lam i)) :
    Co.mov w k z ∈ IntSpan D w (X.fm.lam i) := by sorry
