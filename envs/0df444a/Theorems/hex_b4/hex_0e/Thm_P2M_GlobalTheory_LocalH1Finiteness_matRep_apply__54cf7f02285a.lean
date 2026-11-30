-- Prove2me | Theorems.hex_b4.hex_0e.Thm_P2M_GlobalTheory_LocalH1Finiteness_matRep_apply__54cf7f02285a
-- name    : P2M_GlobalTheory_LocalH1Finiteness_matRep_apply__54cf7f02285a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:16.351987+00:00
-- url     : https://prove2.me/theorems/b40e6822-1540-5c88-a3c1-1022dcb657d8
-- title:
--   P2 M Global Theory Local H1 Finiteness mat Rep apply  54cf7f02285a: P2 M Global Theory Local H1 Finiteness mat Rep apply  54cf7f02285a
-- statement:
--   The P2 M Global Theory Local H1 Finiteness mat Rep apply  54cf7f02285a construction uses the P2 M Global Theory Local H1 Finiteness mat Rep apply  54cf7f02285a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalH1fFiniteDimensional.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalH1fFiniteDimensional.lean#L13-L15

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_50.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalH1fFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open GlobalTheory GlobalTheory.LocalH1Finiteness

theorem P2M_GlobalTheory_LocalH1Finiteness_matRep_apply__54cf7f02285a {l : ℕ} [Fact l.Prime] {K LL : FinExt l} {k : ℕ}
    (M : ↥(GK K) →* Matrix (Fin k) (Fin k) ↥LL.1) (g : ↥(GK K)) (v : Fin k → ↥LL.1) (a : Fin k) :
    matRep M g v a = ∑ b, M g a b * v b := by sorry

alias «GlobalTheory».«LocalH1Finiteness».«matRep_apply'» := P2M_GlobalTheory_LocalH1Finiteness_matRep_apply__54cf7f02285a
