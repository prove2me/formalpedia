-- Prove2me | Theorems.hex_af.hex_43.Thm_GlobalTheory_TypePlace_conj_ne_one
-- name    : GlobalTheory.TypePlace.conj_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:43:32.97875+00:00
-- url     : https://prove2.me/theorems/af43c3d1-ae2b-599f-846d-a37cc2244419
-- title:
--   Type Place: conj ne one
-- statement:
--   The Type Place construction uses the conj ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfStabilizerTrivial.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfStabilizerTrivial.lean#L35-L40

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixOfStabilizerTrivial
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlaceOfEmbedding
import Definitions.hex_72.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfStabilizerTrivial
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_bc.hex_2c.Thm_Formalism_HC_HostRaw_conj_ne_one
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.TypePlace

theorem GlobalTheory.TypePlace.conj_ne_one {R : Ranks} (H : Host R) : H.conj ≠ 1 := by sorry
