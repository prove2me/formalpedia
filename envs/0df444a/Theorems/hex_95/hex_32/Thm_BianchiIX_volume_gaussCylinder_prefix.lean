-- Prove2me | Theorems.hex_95.hex_32.Thm_BianchiIX_volume_gaussCylinder_prefix
-- name    : BianchiIX.volume_gaussCylinder_prefix
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-04T16:41:18.790197+00:00
-- url     : https://prove2.me/theorems/95327401-9cd5-4211-afc3-83fbaf9664fe
-- title:
--   Exact length of a continued-fraction cylinder
-- statement:
--   Let $a=(a_j)_{j\geq0}$ be positive integers and write
--   $g_b(x)=1/(b+x)$ and $G_n=g_{a_0}\circ\cdots\circ g_{a_{n-1}}$, with $G_0$ the identity.
--   Define $q_{-1}=0$, $q_0=1$, and $q_{n+1}=a_nq_n+q_{n-1}$. Set
--   $$Q_n(x)=q_n+q_{n-1}x,\qquad L_n(x)=-2\log Q_n(x).$$
--
--   Write $C_n=G_n((0,1))$ and
--   $$\ell_n=\frac1{q_n(q_n+q_{n-1})}.$$
--   Let $\lambda$ denote Lebesgue measure on $\mathbb R$.
--   For every $n\geq0$, $\lambda(C_n)=\ell_n$.
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Statistics/GaussDensity.lean#L45-L74

import Definitions.hex_14.hex_9e.Def_BianchiIX_Statistics_GaussInverse
import Definitions.hex_be.hex_e5.Def_BianchiIX_Statistics_GaussCoding
import Definitions.hex_28.hex_9d.Def_BianchiIX_Statistics_GaussCylinders
import Definitions.hex_28.hex_45.Def_BianchiIX_Statistics_GaussDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.JacobianOneDim

open BianchiIX
noncomputable section
open Set MeasureTheory
open scoped ENNReal

theorem BianchiIX.volume_gaussCylinder_prefix (a : ℕ → ℕ+) (n : ℕ) :
    volume (gaussCylinder (digitPrefix a n)) = ENNReal.ofReal (gaussPrefixLength a n) := by sorry
