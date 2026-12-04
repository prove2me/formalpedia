-- Prove2me | Theorems.hex_b7.hex_e4.Thm_GlobalTheory_GO_spKer_colTo_low
-- name    : GlobalTheory.GO.spKer_colTo_low
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:56:46.175807+00:00
-- url     : https://prove2.me/theorems/b7e4aa6f-4f84-5031-8378-5b0cf60263f8
-- title:
--   GO: sp Ker col To low
-- statement:
--   The GO construction uses the sp Ker col To low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L182-L192

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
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
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] [StarRing K]
attribute [instance] MemOn.grpG MemOn.actD
variable (F : ℕ → GFam K) (n m : ℕ) (C : MemOn (F (n + 1))) (T : MemOn (F m))
variable {F n m C T}
variable (kk : KerFam F) (k1 : ∀ al : (F n).β, ClsKer ((F n).mem al) C.gsd) (k2 : ClsKer C.gsd T.gsd)
variable {hS : ∀ i, (spFam F n m C T i).Ok}

theorem GlobalTheory.GO.spKer_colTo_low (hm : n < m) (hF : ∀ i, (F i).Ok) (φ : (F 0).Forms) (i : ℕ) (hi : i ≤ n) (al : (F i).β) :
    (spKer kk k1 k2).colTo hS i (spIn n m C T 0 φ) (.mat al hi) = kk.colTo hF i φ al := by sorry
