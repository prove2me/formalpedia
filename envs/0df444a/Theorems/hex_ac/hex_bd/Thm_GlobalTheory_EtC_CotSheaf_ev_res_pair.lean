-- Prove2me | Theorems.hex_ac.hex_bd.Thm_GlobalTheory_EtC_CotSheaf_ev_res_pair
-- name    : GlobalTheory.EtC.CotSheaf.ev_res_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:25.779157+00:00
-- url     : https://prove2.me/theorems/acbd724b-273b-58f1-b35e-53cae24618a4
-- title:
--   Cot Sheaf: ev res pair
-- statement:
--   The Cot Sheaf construction uses the ev res pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSheafProjBundleCochainPresheafEtale.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSheafProjBundleCochainPresheafEtale.lean#L40-L51

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_4b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SxProdIsoHomSnd
import Definitions.hex_bd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSheafProjBundleCochainPresheafEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
open CupSpec
variable {R : Type} [CommRing R] {q N : ℕ} {I : Cx R} {n : ℤ}

theorem GlobalTheory.EtC.CotSheaf.ev_res_pair {U W W' : Scheme.{0}} (α : Cochain ((chains R).obj (sch.obj U ⨯ fibQ q N)) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (y : Sx (sch.obj U ⨯ fibQ q N) p W) (w : W' ⟶ W) :
    Sec.res w (ev α p s h W y) =
      ev (I := I) (E := sch.obj W' ⨯ fibQ q N) (((cotPre R q N I n).map (w ≫ fstHom y).op).hom α) p s h W'
        (sxPair (schSx (𝟙 W') p) ((y.map prod.snd).res w)) := by sorry
