-- Prove2me | Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
-- name    : DirichletTransform.eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:44:06.138219+00:00
-- url     : https://prove2.me/theorems/88ba2a86-b193-5239-9154-f3337cb3b60b
-- title:
--   Dirichlet Transform: eq On carlson RSlit Domain of eq On right Half Plane
-- statement:
--   Agreement on the right half-plane determines a holomorphic function on the product
--   slit plane uniquely. This is the node-variable permanence principle.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L34-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L34-L43

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    {F G : (ι → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F carlsonRSlitDomain)
    (hG : AnalyticOnNhd ℂ G carlsonRSlitDomain)
    (hFG : Set.EqOn F G carlsonRVariableDomain) : Set.EqOn F G carlsonRSlitDomain := by sorry
