-- Prove2me | Theorems.hex_9a.hex_ca.Thm_Formalism_L2_Col_fv_f_eq
-- name    : Formalism.L2.Col.fv_f_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:16:43.515221+00:00
-- url     : https://prove2.me/theorems/9aca6998-507c-5411-a8ee-1cdd4ff243dd
-- title:
--   Col: fv f eq
-- statement:
--   The Col construction uses the fv f eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L90-L104

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
variable (h : BasePi ST π)
variable (SG : Finset (Pl E)) (c₀ : DiaG E ST)
omit h

theorem Formalism.L2.Col.fv_f_eq (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hyU : y ∈ UAd hc n) (d : DecoSet E n ST SG)
    (hd : decoOfD n ST SG c₀ y = d) (P : ST) (z : Sp E n) (hz : z ∈ d.1.at P.1) :
    d.1.N = Formalism.UG.CS.globLat y (stdLat E n) ∧ d.1.f P z = (c₀ P).1 * redA P.1 (pullV y z (lastIdx n)) := by sorry
