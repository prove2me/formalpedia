-- Prove2me | Theorems.hex_96.hex_72.Thm_GlobalTheory_T_lseq_of_flat_tower
-- name    : GlobalTheory.T.lseq_of_flat_tower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:06.333499+00:00
-- url     : https://prove2.me/theorems/9672e2ee-fafe-5959-ae8f-27a3eb07eec8
-- title:
--   T: lseq of flat tower
-- statement:
--   The T construction uses the lseq of flat tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTowerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTowerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_ab.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lseq_of_flat_tower : ∀ (W : Type) [CommRing W] (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W)) (hψ : ∀ n j, Function.Bijective ((ψ n).mapH j)), (∀ c, FlatL l c (Kt c)) → (∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j)) → ∀ j, Nonempty (LSeq l (tsys l Kt ψ hψ j) (tsys l Kt ψ hψ (j + 1))) := by sorry
