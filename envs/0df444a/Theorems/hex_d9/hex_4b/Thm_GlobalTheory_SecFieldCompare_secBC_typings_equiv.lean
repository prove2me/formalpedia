-- Prove2me | Theorems.hex_d9.hex_4b.Thm_GlobalTheory_SecFieldCompare_secBC_typings_equiv
-- name    : GlobalTheory.SecFieldCompare.secBC_typings_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:09.553479+00:00
-- url     : https://prove2.me/theorems/d94b404d-7df8-5df3-a4aa-5a9441cc9b84
-- title:
--   Sec Field Compare: sec BC typings equiv
-- statement:
--   The Sec Field Compare construction uses the sec BC typings equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecBCIffSecBCTest.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecBCIffSecBCTest.lean#L93-L100

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_66.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SectionBaseChange
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecBCIffSecBCTest
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_f3.hex_3b.Thm_GlobalTheory_CoefChangeCompare_exists_testRing_ext
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.SecFieldCompare
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map
  map_cancel hasBC_of exists_testRing_ext)
open GlobalTheory.IndefiniteRowSideFullHecke.SectionBaseChangeTests (IsBCTest SecBCTest SecBCAll)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F)
variable (Xo)

theorem GlobalTheory.SecFieldCompare.secBC_typings_equiv :
    (Formalism.L2.Pj.SecBC Xo hle ↔ ∀ a n, GlobalTheory.IndefiniteRowSideFullHecke.SectionBaseChangeTests.SecBC Xo hle a n) ∧
    (Formalism.L2.Pj.SecBC Xo hle ↔ SecBCAll Xo hle) ∧
    (∀ (a : (E →+* ℂ) × ℕ → ℕ) (n m : ℕ) (f' : Rul Xo c') (as : Fin m → c'.F) (fs : Fin m → Rul Xo c),
      f' ∈ sec Xo c' a n → (∀ i, fs i ∈ sec Xo c a n) → (IsBC hle f' as fs ↔ IsBCTest hle f' as fs)) ∧
    (Formalism.L2.Pj.SecBC Xo hle ↔ ∀ a n, SecBCTest Xo hle a n) := by sorry
