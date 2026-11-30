-- Prove2me | Theorems.hex_b7.hex_ed.Thm_OAI_Solenoidal_Computing_int_add
-- name    : OAI.Solenoidal.Computing.int_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T01:51:47.931875+00:00
-- url     : https://prove2.me/theorems/b7ed6b7b-4485-4107-993a-dc2b88d7150b
-- title:
--   Integer addition is primitive recursive
-- statement:
--   Primitive recursion is taken in the sense of encodable types: each type in question carries a fixed encoding into $\mathbb{N}$, and a function between such types is *primitive recursive* if, read through the encodings, it becomes a primitive recursive function on natural numbers (Mathlib's notion `Primrec`; a two-argument function is primitive recursive if it is so as a function on pairs). Integers are encoded by $n\mapsto 2n$ for $n\ge0$ and $-(n+1)\mapsto 2n+1$.
--
--   **Theorem.** Addition of integers,
--
--   $$
--   \mathbb{Z}\times\mathbb{Z}\to\mathbb{Z},\qquad (a,b)\mapsto a+b,
--   $$
--
--   is primitive recursive.
--
--   This is one of the basic closure facts from which primitive recursiveness of rational arithmetic is derived, and through it the algorithms that approximate the forcing field and its derivatives by rational numbers.
--
--   **Formalization Note** The statement is `Primrec₂ ((·+·) : ℤ → ℤ → ℤ)` for Mathlib's `Primcodable ℤ` instance; integers are handled through the two constructors `Int.ofNat n` and `Int.negSucc n` $=-(n+1)$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/SheetFlows/Computing.lean#L88-L103

import Mathlib
import Definitions.hex_2f.hex_42.Def_SolenoidalSheetPrograms
import Definitions.hex_d0.hex_7b.Def_OAI_MathematicalPhysics_SheetFlows_DirectForce
import Definitions.hex_bf.hex_fe.Def_OAI_MathematicalPhysics_SheetFlows_Profiles
import Definitions.hex_1d.hex_34.Def_OAI_MathematicalPhysics_SheetFlows_Clocks
import Definitions.hex_88.hex_10.Def_OAI_MathematicalPhysics_SheetFlows_Differential
import Definitions.hex_23.hex_87.Def_OAI_MathematicalPhysics_SheetFlows_ScheduledForce
import Definitions.hex_41.hex_b8.Def_OAI_MathematicalPhysics_SheetFlows_ClassicalRegularity
import Definitions.hex_c2.hex_ed.Def_OAI_MathematicalPhysics_SheetFlows_EnergyIdentities
import Definitions.hex_96.hex_f6.Def_OAI_MathematicalPhysics_SheetFlows_RectangleGeometry
import Definitions.hex_08.hex_91.Def_OAI_MathematicalPhysics_SheetFlows_Trajectories
import Definitions.hex_76.hex_e5.Def_OAI_MathematicalPhysics_SheetFlows_Pulses
import Definitions.hex_83.hex_16.Def_OAI_MathematicalPhysics_SheetFlows_Localization
import Definitions.hex_d6.hex_78.Def_OAI_MathematicalPhysics_SheetFlows_ShearCore
import Definitions.hex_7a.hex_01.Def_OAI_MathematicalPhysics_SheetFlows_Routing
import Definitions.hex_cc.hex_23.Def_OAI_MathematicalPhysics_SheetFlows_JetCalculus
import Definitions.hex_55.hex_61.Def_OAI_MathematicalPhysics_SheetFlows_JetProfiles
import Definitions.hex_ca.hex_d3.Def_OAI_MathematicalPhysics_SheetFlows_BoxJets
import Definitions.hex_46.hex_59.Def_OAI_MathematicalPhysics_SheetFlows_RationalFormula
import Definitions.hex_e4.hex_8c.Def_OAI_MathematicalPhysics_SheetFlows_FormulaProfiles
import Definitions.hex_93.hex_00.Def_OAI_MathematicalPhysics_SheetFlows_RationalBalls
import Definitions.hex_ba.hex_08.Def_OAI_MathematicalPhysics_SheetFlows_Computing

open OAI OAI.Solenoidal OAI.Solenoidal.Computing
open Encodable

theorem OAI.Solenoidal.Computing.int_add : Primrec₂ ((·+·) : ℤ → ℤ → ℤ) := by sorry
