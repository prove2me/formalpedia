-- Prove2me | Theorems.hex_51.hex_6c.Thm_P2M_GlobalTheory_T_covers_of_action__26578e4746c7
-- name    : P2M_GlobalTheory_T_covers_of_action__26578e4746c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:38.431918+00:00
-- url     : https://prove2.me/theorems/516cc932-1800-511d-a8e9-e3f071f280b1
-- title:
--   P2 M Global Theory T covers of action  26578e4746c7: P2 M Global Theory T covers of action  26578e4746c7
-- statement:
--   The P2 M Global Theory T covers of action  26578e4746c7 construction uses the P2 M Global Theory T covers of action  26578e4746c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoversOfActionStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoversOfActionStatement.lean#L11-L12

import Mathlib
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversOfAction
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_59.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversOfActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_covers_of_action__26578e4746c7 : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (γ : TameGal ↥LL.1 l e a), ∀ k ∈ ϖ.GKinf, (∀ x : Om l, x ^ l ^ a = x → k x = x ^ l ^ γ.shift.val) → k (ϖ.seq 0) = (((γ.left : (↥LL.1)ˣ) : ↥LL.1) : Om l) * ϖ.seq 0 → Covers ↥LL.1 (thetaW a LL) ϖ k γ := by sorry

alias «GlobalTheory».«T».«covers_of_action'» := P2M_GlobalTheory_T_covers_of_action__26578e4746c7
