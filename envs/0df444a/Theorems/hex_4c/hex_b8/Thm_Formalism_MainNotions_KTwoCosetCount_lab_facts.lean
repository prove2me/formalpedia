-- Prove2me | Theorems.hex_4c.hex_b8.Thm_Formalism_MainNotions_KTwoCosetCount_lab_facts
-- name    : Formalism.MainNotions.KTwoCosetCount.lab_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:39:36.536874+00:00
-- url     : https://prove2.me/theorems/4cb8fec9-fda0-59f5-93a5-40377305b354
-- title:
--   KTwo Coset Count: lab facts
-- statement:
--   The KTwo Coset Count construction uses the lab facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KTwoCosetCount.lean#L149-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KTwoCosetCount.lean#L149-L162

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.KTwoCosetCount.lab_facts (hMI : KTwoMinorIntegrality.MinorInt) (X : TermTie D) {u : D.what₂.Word} (hT : LatticeIndexAndWeightTheory.TieOK X u)
    (t : D.s.Term u u) {j : ℕ} (hj : j ≤ D.R.rS) (htj : LatticeIndexAndWeightTheory.jOf X t = j) :
    (∀ l, IsIntegral ℤ (KappaEndpoints.k2lab X t l)) ∧ (∀ l, j < l → KappaEndpoints.k2lab X t l = 0) ∧
      KappaEndpoints.k2lab X t 0 = 1 := by sorry
