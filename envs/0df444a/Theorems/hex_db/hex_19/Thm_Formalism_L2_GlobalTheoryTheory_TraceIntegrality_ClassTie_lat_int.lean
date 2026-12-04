-- Prove2me | Theorems.hex_db.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClassTie_lat_int
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClassTie.lat_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:49:31.728418+00:00
-- url     : https://prove2.me/theorems/db19d09d-8643-55f7-a835-6cec867350f3
-- title:
--   Class Tie: lat int
-- statement:
--   The Class Tie construction uses the lat int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L28-L48

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClassTie.lat_int {hc : Formalism.BasicNotions.CMData F E} {S : Formalism.BasicNotions.HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Formalism.L2.Herm.Af F))} {cls : Type} {stab : cls → Type}
    [∀ c, Group (stab c)] {lat : cls → Submodule (𝓞 E) S.V}
    (X : Formalism.L2.Herm.ClassTie hc S Lb U stab lat) (hLb : Lb ≤ Formalism.L2.Herm.dualL hc S Lb) (c : cls)
    {x y : S.V} (hx : x ∈ lat c) (hy : y ∈ lat c) : S.hT x y ∈ (algebraMap (𝓞 E) E).range := by sorry
