-- Prove2me | Theorems.hex_58.hex_04.Thm_Formalism_L2_G_chi_mem_subfield
-- name    : Formalism.L2.G.chi_mem_subfield
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:59.042508+00:00
-- url     : https://prove2.me/theorems/5804bddb-e03a-5a42-af78-293ef15484a2
-- title:
--   G: chi mem subfield
-- statement:
--   The G construction uses the chi mem subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/ChiMemSubfield.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/ChiMemSubfield.lean#L18-L27

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}

theorem Formalism.L2.G.chi_mem_subfield {S : StepLevel F E σ J T f bad} {G : GLoc F E σ gp} {a t nb skip fc : ℕ} {zl : Bool}
    (X : GLev S G a t nb skip fc zl) (K : Subfield ℂ) (hψ : ∀ i v h x, G.psi0 i v h x ∈ K)
    (hχ : ∀ i v h b, b < nb → ∀ x, G.chiB i v h b x ∈ K) (κ : S.U) : ((S.chi κ : ℂˣ) : ℂ) ∈ K := by sorry
