-- Prove2me | Theorems.hex_74.hex_d0.Thm_Formalism_L2_Col_ctl_unitV_glm
-- name    : Formalism.L2.Col.ctl_unitV_glm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:46:09.204059+00:00
-- url     : https://prove2.me/theorems/74d089ef-9f43-553f-8fd3-30e5b2e2f55f
-- title:
--   Col: ctl unit V glm
-- statement:
--   The Col construction uses the ctl unit V glm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L524-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L524-L540

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ctl_unitV_glm {K k' : Type} [Field K] [Field k'] (e : (𝓞 E ⧸ P.asIdeal) ≃+* k') (σ₀ : K →+* ℂ)
    (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a : E) : σ₀ (LocE.unitV χ a) = glmChi e σ₀ χ (e (redP P a)) := by sorry
