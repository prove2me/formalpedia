-- Prove2me | Theorems.hex_4f.hex_65.Thm_Formalism_MainNotions_G_KAat_compan_mvL
-- name    : Formalism.MainNotions.G.KAat.compan_mvL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:39:45.684485+00:00
-- url     : https://prove2.me/theorems/4f65baa1-f88b-559d-bb04-c35efa118744
-- title:
--   KAat: compan mv L
-- statement:
--   The KAat construction uses the compan mv L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ToLEInvApply.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ToLEInvApply.lean#L102-L107

import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {N : ℕ}

theorem Formalism.MainNotions.G.KAat.compan_mvL (J : Matrix (Fin N) (Fin N) E) (a : 𝓞 E) (γ : GL (Fin N) E) (hγ : γ ∈ UJ (sp.cm.sig : E →+* E) J)
    (Λ : Submodule (𝓞 E) (Fin N → E)) : compan (sp := sp) J a (mvL γ Λ) = mvL γ (compan (sp := sp) J a Λ) := by sorry
