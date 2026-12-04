-- Prove2me | Theorems.hex_b8.hex_10.Thm_GlobalTheory_DetIndexPf_val_det_le
-- name    : GlobalTheory.DetIndexPf.val_det_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:44:45.82964+00:00
-- url     : https://prove2.me/theorems/b8103db4-dae4-5942-a8fd-183803831e2c
-- title:
--   Det Index Pf: val det le
-- statement:
--   The Det Index Pf construction uses the val det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValDetLe.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValDetLe.lean#L9-L39

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
open GlobalTheory GlobalTheory.DetIndexPf

theorem GlobalTheory.DetIndexPf.val_det_le {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {r : ℕ}
    (A C : Matrix (Fin r) (Fin r) K)
    (h : localization₂ w.asIdeal (Submodule.span (𝓞 K) (Set.range fun j : Fin r => fun a : Fin r => A a j)) ≤
      localization₂ w.asIdeal (Submodule.span (𝓞 K) (Set.range fun j : Fin r => fun a : Fin r => C a j))) :
    w.valuation K A.det ≤ w.valuation K C.det := by sorry
