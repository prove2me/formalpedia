-- Prove2me | Theorems.hex_6d.hex_fb.Thm_UpperTheory_GalS_splitBC_of_galIso
-- name    : UpperTheory.GalS.splitBC_of_galIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:02.162785+00:00
-- url     : https://prove2.me/theorems/6dfbd280-d45d-5243-b8b9-d162d52aa1b1
-- title:
--   Gal S: split BC of gal Iso
-- statement:
--   The Gal S construction uses the split BC of gal Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SplitBCOfGalIso.lean#L97-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SplitBCOfGalIso.lean#L97-L149

import Definitions.hex_97.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
import Definitions.hex_4d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisOfUnramifiedMatch
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitBCOfGalIso
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_b9.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SplitBCOfGalIso
import Theorems.hex_68.hex_c3.Thm_GlobalTheory_RowTie_splitBC_of_galIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory UpperTheory.GalS
open Polynomial
local notation "Part" => Formalism.BasicNotions.Part

theorem UpperTheory.GalS.splitBC_of_galIso : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N)
    (i : N.Loc), GalIsoN N A i → GlobalTheory.RowTie.ChebSplit N → GlobalTheory.RowCopy.IsobaricDiscreteSelfDualStrongMultiplicityOne N A →
    GlobalTheory.RowTie.SplitBC N A i := by sorry
