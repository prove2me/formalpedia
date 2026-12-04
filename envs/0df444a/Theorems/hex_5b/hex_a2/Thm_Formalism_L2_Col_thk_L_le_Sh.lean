-- Prove2me | Theorems.hex_5b.hex_a2.Thm_Formalism_L2_Col_thk_L_le_Sh
-- name    : Formalism.L2.Col.thk_L_le_Sh
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:15:14.12379+00:00
-- url     : https://prove2.me/theorems/5ba224f7-262e-55c9-9f21-7f3a811b768b
-- title:
--   Col: thk L le Sh
-- statement:
--   The Col construction uses the thk L le Sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHK.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHK.lean#L26-L32

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (SG : Finset (Pl E)) (H : Subgroup (GLG E n SG)) {π : 𝓞 E}
  (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h

theorem Formalism.L2.Col.thk_L_le_Sh (z : Fin n → Rv) (hz : z ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹)) :
    z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)) := by sorry
