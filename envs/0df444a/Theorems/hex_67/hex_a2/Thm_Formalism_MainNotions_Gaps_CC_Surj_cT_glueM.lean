-- Prove2me | Theorems.hex_67.hex_a2.Thm_Formalism_MainNotions_Gaps_CC_Surj_cT_glueM
-- name    : Formalism.MainNotions.Gaps.CC.Surj.cT_glueM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:20.04364+00:00
-- url     : https://prove2.me/theorems/67a28662-7c6b-5fee-88ba-2ce3c7298a1a
-- title:
--   Surj: c T glue M
-- statement:
--   The Surj construction uses the c T glue M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountSurj.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountSurj.lean#L118-L122

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {R : Type} [CommRing R] {I : Type} [Fintype I] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.CC.Surj.cT_glueM (τ : R →+* R) {e : I → R} (hτ : ∀ i, τ (e i) = e i) (A : I → Matrix n n R) :
    cT τ (glueM e A) = glueM e (fun i => cT τ (A i)) := by sorry
