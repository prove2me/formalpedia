-- Prove2me | Theorems.hex_99.hex_e1.Thm_Formalism_L2_Col_frm_root
-- name    : Formalism.L2.Col.frm_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:00:32.080825+00:00
-- url     : https://prove2.me/theorems/99e1151d-e417-5179-a8d5-49e4574d5752
-- title:
--   Col: frm root
-- statement:
--   The Col construction uses the frm root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainFrmOk.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainFrmOk.lean#L36-L46

import Definitions.hex_85.hex_27.Def_Formalism_LocalToGlobal_Columns_TargetChF
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_42.hex_22.Def_Formalism_LocalToGlobal_Columns_ChainFrmOk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
variable (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q)

theorem Formalism.L2.Col.frm_root (hroot : ∀ c : ↥Θ.grp, ∃ m : ℕ, 0 < m ∧ ((Θ.chr c : X.Kˣ) : X.K) ^ m = 1) (g : FrmG Λ Θ) :
    ∃ m : ℕ, 0 < m ∧ (((Λ.chr g.2.1 * Θ.chr g.2.2 : X.Kˣ)) : X.K) ^ m = 1 := by sorry
