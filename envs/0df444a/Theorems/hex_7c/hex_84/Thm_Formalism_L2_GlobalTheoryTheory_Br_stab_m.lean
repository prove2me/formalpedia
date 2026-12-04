-- Prove2me | Theorems.hex_7c.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_Br_stab_m
-- name    : Formalism.L2.GlobalTheoryTheory.Br.stab_m
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:30:06.852531+00:00
-- url     : https://prove2.me/theorems/7c84e7f9-285d-5afa-84e4-b4b2cb40eda7
-- title:
--   Br: stab m
-- statement:
--   The Br construction uses the stab m property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsOfLatticeExtension.lean#L282-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsOfLatticeExtension.lean#L282-L314

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases (frameTranslate)
open Formalism.MainNotions.product_first_zeroth_parts TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.Br.stab_m (Tf : FormsTiedSym D u Ch chOf) (hE : ExtLevS Tf)
    (c : (D.fm u).clsP) (γ : GL (Fin (D.R.N D.R.m - 1)) D.host.E) (κ : Tf.clsP.lev.U)
    (hst : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * (Tf.clsP.y c).1 * κ.1 = (Tf.clsP.y c).1)
    (Γ0 : GL (Fin (D.R.N D.R.m)) D.host.E)
    (hΓ0E : IsExt D Tf.til.z0 (RingHom.id D.host.E) (γ : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
        (Γ0 : Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) D.host.E)) :
    ∃ κm : (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U, ((Tf.cls D.R.m le_rfl (Or.inr rfl)).y ((D.fm u).til c)).1 =
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) ((Tf.til.ga c).1⁻¹ * Γ0 * (Tf.til.ga c).1) * ((Tf.cls D.R.m le_rfl (Or.inr rfl)).y ((D.fm u).til c)).1 * κm.1 ∧
      (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi κm : ℂˣ) : ℂ) = ((Tf.clsP.lev.chi κ : ℂˣ) : ℂ) := by sorry
