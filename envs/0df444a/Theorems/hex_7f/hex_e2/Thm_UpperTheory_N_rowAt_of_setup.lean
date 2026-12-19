-- Prove2me | Theorems.hex_7f.hex_e2.Thm_UpperTheory_N_rowAt_of_setup
-- name    : UpperTheory.N.rowAt_of_setup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:19:18.783343+00:00
-- url     : https://prove2.me/theorems/7fe2c3c9-7255-5c17-9dfb-55e60fa5ff8a
-- title:
--   N: row At of setup
-- statement:
--   The N construction uses the row At of setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/RowAtOfSetup.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/RowAtOfSetup.lean#L12-L41

import Mathlib
import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_a8.hex_47.Def_Development_AutomorphicArithmetic_ResidueCharacters_ConclusionSplitOfHub
import Definitions.hex_a5.hex_2e.Def_Development_AutomorphicArithmetic_ResidueCharacters_PlaceTypeConj
import Definitions.hex_0a.hex_b4.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenUnitInvariantsLe
import Definitions.hex_4f.hex_19.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocAll
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_85.hex_7a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowAtOfSetup
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink

theorem UpperTheory.N.rowAt_of_setup (hP : Hypotheses₂) (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc)
    (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ) (S : Setup L nch HW X C₂) :
    UpperTheory.N.RowAt L X.ρ 6000 30000 := by sorry
