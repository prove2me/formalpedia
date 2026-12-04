-- Prove2me | Theorems.hex_83.hex_db.Thm_Formalism_L2_Col_ookCstR_base
-- name    : Formalism.L2.Col.ookCstR_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:26:57.921925+00:00
-- url     : https://prove2.me/theorems/83dbdabd-8cb3-59e1-a985-3bb11c123c83
-- title:
--   Col: ook Cst R base
-- statement:
--   The Col construction uses the ook Cst R base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOk.lean#L235-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOk.lean#L235-L244

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
variable {Ch}

theorem Formalism.L2.Col.ookCstR_base (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (G : ChGlob X R.m) {m2 : ℕ}
    (hm : R.m = m2 + 2) : OcbBase Ch sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S G) m2 := by sorry
