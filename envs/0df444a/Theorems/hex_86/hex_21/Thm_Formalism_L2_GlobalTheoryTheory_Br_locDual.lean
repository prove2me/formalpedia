-- Prove2me | Theorems.hex_86.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_Br_locDual
-- name    : Formalism.L2.GlobalTheoryTheory.Br.locDual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:39:42.976224+00:00
-- url     : https://prove2.me/theorems/86213243-a73f-5394-a985-7816c4326056
-- title:
--   Br: loc Dual
-- statement:
--   The Br construction uses the loc Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClsCrdEqGlob.lean#L55-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClsCrdEqGlob.lean#L55-L75

import Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
import Definitions.hex_a8.hex_34.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapPropertiesOfSymmetricForms
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.locDual (w : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Λ : Submodule (𝓞 E) (Fin n → E))
    (z : Fin n → E) (hz : z ∈ Formalism.UG.CS.globLat g Λ) :
    ((bc (prV (E := E) w) g)⁻¹ : GL (Fin n) (E ⊗[F] w.adicCompletion F)).1 *ᵥ (fun a => inclE (F := F) (w.adicCompletion F) (z a)) ∈
      latS (F := F) (w.adicCompletion F) (intV E w) Λ := by sorry
