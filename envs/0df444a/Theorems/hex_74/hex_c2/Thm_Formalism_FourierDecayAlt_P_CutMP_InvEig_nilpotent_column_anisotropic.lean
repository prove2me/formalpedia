-- Prove2me | Theorems.hex_74.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_nilpotent_column_anisotropic
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.nilpotent_column_anisotropic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:02:06.631997+00:00
-- url     : https://prove2.me/theorems/74c25a11-46e9-581f-b564-0ff54dddca43
-- title:
--   Inv Eig: nilpotent column anisotropic
-- statement:
--   The Inv Eig construction uses the nilpotent column anisotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L122-L124

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.nilpotent_column_anisotropic {m : B.Mat k r} (hm : m ∈ Nset k r) (i j : Fin (2 * r + k + 1)) (hj1 : r ≤ j.val)
    (hj2 : j.val ≤ r + k) (hi : r ≤ i.val) : m i j = if i = j then 1 else 0 := by sorry
