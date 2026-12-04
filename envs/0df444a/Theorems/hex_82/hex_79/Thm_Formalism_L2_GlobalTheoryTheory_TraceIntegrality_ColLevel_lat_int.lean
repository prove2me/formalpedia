-- Prove2me | Theorems.hex_82.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ColLevel_lat_int
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ColLevel.lat_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:28:31.403461+00:00
-- url     : https://prove2.me/theorems/82797e46-5991-5f88-b846-87528e8ab806
-- title:
--   Col Level: lat int
-- statement:
--   The Col Level construction uses the lat int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L50-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L50-L73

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ColLevel.lat_int {R : Formalism.BasicNotions.Ranks} {sp : Formalism.BasicNotions.Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hcp : ι → Formalism.BasicNotions.HCParam R} {C : Formalism.BasicNotions.ColumnChain R ι hcp}
    {A : Formalism.BasicNotions.ColumnsAtT R C} {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    (L : Formalism.BasicNotions.ColLevel R F E sp gp C A clsLat) (c : C.cls 0)
    {x y : (sp.X 0).V} (hx : x ∈ clsLat 0 c) (hy : y ∈ clsLat 0 c) :
    (sp.X 0).hT x y ∈ (algebraMap (𝓞 E) E).range := by sorry
