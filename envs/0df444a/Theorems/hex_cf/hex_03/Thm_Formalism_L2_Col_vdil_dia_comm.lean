-- Prove2me | Theorems.hex_cf.hex_03.Thm_Formalism_L2_Col_vdil_dia_comm
-- name    : Formalism.L2.Col.vdil_dia_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:45:20.247333+00:00
-- url     : https://prove2.me/theorems/cf03789c-786a-507d-b66d-867035aa6f33
-- title:
--   Col: vdil dia comm
-- statement:
--   The Col construction uses the vdil dia comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L279-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L279-L280

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) {π : 𝓞 E} (h : BasePi ST π)
  (v : HeightOneSpectrum (𝓞 F))
variable (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.vdil_dia_comm (c c' : DiaG E ST) (d : DecoSet E n ST SG) : (d.dia c).dia c' = (d.dia c').dia c := by sorry
