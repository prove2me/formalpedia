-- Prove2me | Theorems.hex_97.hex_3e.Thm_GlobalTheory_Mem_Col2_OneLevel_basePt_of
-- name    : GlobalTheory.Mem.Col2.OneLevel.basePt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:06.016274+00:00
-- url     : https://prove2.me/theorems/973eedeb-148d-52f2-ba01-98821cd7a4d2
-- title:
--   One Level: base Pt of
-- statement:
--   The One Level construction uses the base Pt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedTopLevelChain.lean#L100-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedTopLevelChain.lean#L100-L128

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_d1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfIffUnitaryDecoration
import Definitions.hex_c7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GloRhoZeroOfCompat
import Definitions.hex_42.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimesOverPlaces
import Definitions.hex_c5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricLevelBoundLe
import Definitions.hex_50.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFlagBasisVectorEqSingleOfNoExtra
import Definitions.hex_f4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChrLast
import Definitions.hex_16.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChain
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.OneLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] (ST SG : Finset (HeightOneSpectrum (𝓞 E)))
variable {hc ST SG}

theorem GlobalTheory.Mem.Col2.OneLevel.basePt_of {k : GL (Fin n) (AfE F E)} (h1 : ∃ p : DecoF E n ∅ ∅ ∅, IsPtOf hc k p ∧ p.deco.1.N = stdLat E n)
    (h2 : ∀ w ∈ SG, bc (prV (E := E) (w.under (𝓞 F))) k = 1)
    (h3 : ∀ P ∈ ST, ∃ c, ∀ (r j : Fin n), r.1 + 1 = n →
      HasRes P (adAt F P ((k⁻¹ : GL (Fin n) (AfE F E)).1 r j)) (if j = r then c else 0)) : BasePt hc ST SG k := by sorry
