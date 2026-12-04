-- Prove2me | Theorems.hex_cb.hex_4d.Thm_GlobalTheory_HeckeRecon_heckeD_add
-- name    : GlobalTheory.HeckeRecon.heckeD_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:21.871476+00:00
-- url     : https://prove2.me/theorems/cb4dcc6a-ef15-5fe8-8dcf-1d2cb4b6e85b
-- title:
--   Hecke Recon: hecke D add
-- statement:
--   The Hecke Recon construction uses the hecke D add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeDEqSum.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeDEqSum.lean#L64-L70

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_0d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeeperCongruenceConjIntoCongruenceStatement
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DoubleCosetOperatorTranslateDeeperLevelEqSmulStatement
import Definitions.hex_42.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivariantIsoOfTranslationStableGraphStatement
import Definitions.hex_78.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeDEqSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HeckeRecon
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.HeckeRecon.heckeD_add {W : Type} [AddCommGroup W] [Module ℂ W] (J : Subgroup (GAf L n)) (D : Set (GAf L n))
    (hfin : {c : GAf L n ⧸ J | ∃ x ∈ D, (x : GAf L n ⧸ J) = c}.Finite) (f f' : GAf L n → W) :
    NG.heckeD J D (f + f') = NG.heckeD J D f + NG.heckeD J D f' := by sorry
