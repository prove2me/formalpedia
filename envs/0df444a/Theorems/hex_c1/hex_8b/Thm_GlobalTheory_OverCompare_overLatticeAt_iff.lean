-- Prove2me | Theorems.hex_c1.hex_8b.Thm_GlobalTheory_OverCompare_overLatticeAt_iff
-- name    : GlobalTheory.OverCompare.overLatticeAt_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:07:57.569993+00:00
-- url     : https://prove2.me/theorems/c18bd73f-89fc-5b90-95f3-40061f8a9b29
-- title:
--   Over Compare: over Lattice At iff
-- statement:
--   The Over Compare construction uses the over Lattice At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OverLatticeIffSelfDualOverBase.lean#L178-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OverLatticeIffSelfDualOverBase.lean#L178-L184

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}

theorem GlobalTheory.OverCompare.overLatticeAt_iff (D : D7) (Lv : LevelData D) (u : D.what₂.Word) :
    OverPlaceIntegralForm.OverLatticeAt D Lv u ↔
      (letI := D.host.cmStar
       Formalism.MainNotions.StandardLattice.SplitsF D (D.mem u).A.T → SplittingProjection.HasOverLattice (Lv u)) := by sorry
