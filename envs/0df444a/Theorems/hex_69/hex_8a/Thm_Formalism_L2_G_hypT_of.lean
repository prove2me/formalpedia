-- Prove2me | Theorems.hex_69.hex_8a.Thm_Formalism_L2_G_hypT_of
-- name    : Formalism.L2.G.hypT_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:26.285101+00:00
-- url     : https://prove2.me/theorems/698a58ef-c5d9-510e-950a-ecb39dcee337
-- title:
--   G: hyp T of
-- statement:
--   The G construction uses the hyp T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePtOneRec.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePtOneRec.lean#L29-L36

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} {p : ℕ} {G : GAtP p}

theorem Formalism.L2.G.hypT_of {L L' : ColLevel R F E sp gp C A clsLat} (hL : L' = L) (t : Formalism.L2.Herm.GLevTie L' G) {nV : ℕ} {W Qq : Type}
    [CommRing W] [Field Qq] [Algebra W Qq] (I : LocId L p nV W Qq) (hfr : t.fr = I.fr) (hspl : t.spl = I.spl)
    (hH : HypAtP I) : HypT t := by sorry
