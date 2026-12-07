-- Prove2me | Theorems.hex_5e.hex_01.Thm_UpperTheory_V_Two_towerTwo
-- name    : UpperTheory.V.Two.towerTwo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:52.721116+00:00
-- url     : https://prove2.me/theorems/5e011498-7be9-5492-b4f8-6433bd456d0c
-- title:
--   Two: tower Two
-- statement:
--   The Two construction uses the tower Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/IsAlgClosureRat.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/IsAlgClosureRat.lean#L87-L96

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_3f.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevUAnti
import Definitions.hex_49.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevelRk
import Definitions.hex_06.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbExists
import Definitions.hex_b9.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbProps
import Definitions.hex_d2.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbField
import Definitions.hex_13.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_RkTransport
import Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GenOfRk
import Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CharStep
import Definitions.hex_cc.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_OrbTwo
import Definitions.hex_56.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneTwo
import Definitions.hex_4d.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QuadStep
import Definitions.hex_91.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_HasMuQ
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbBasic
import Definitions.hex_6f.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DegBasic
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LayerFn
import Definitions.hex_d9.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CompIndex
import Definitions.hex_92.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ShaTwo
import Definitions.hex_90.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IsAlgClosureRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Two

theorem UpperTheory.V.Two.towerTwo (hFW : Published.FerreroWashington) (M : AbF) : ∃ R : ℕ, ∀ q d : ℕ, PrimePair M.m q d →
    ∀ (L : Type) [Field L] [NumberField L], IsAbField (base2 M q d) L →
      Tower.GenLE ℤ_[2] (Tower.XX 2 L) R ∧ Tower.IsTower 2 L R := by sorry
