-- Prove2me | Theorems.hex_da.hex_4c.Thm_Formalism_L2_Col_frmGSD_ok_of_empty
-- name    : Formalism.L2.Col.frmGSD_ok_of_empty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:56:54.679595+00:00
-- url     : https://prove2.me/theorems/da4ca1a1-45a8-5a4c-b6a9-1db3a1692ae6
-- title:
--   Col: frm GSD ok of empty
-- statement:
--   The Col construction uses the frm GSD ok of empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TargetChF.lean#L37-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TargetChF.lean#L37-L79

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_85.hex_27.Def_Formalism_LocalToGlobal_Columns_TargetChF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem Formalism.L2.Col.frmGSD_ok_of_empty (hX : X.Ok) (hQ : Q = ∅) (C : CoefPk X n (DecoSet X.E n ST SG)) (hC : C.Eqv)
    (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) : (frmGSD (C.pull DecoF.deco) Λ Θ).Ok := by sorry
