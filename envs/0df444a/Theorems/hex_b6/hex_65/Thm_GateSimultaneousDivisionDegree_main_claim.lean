-- Prove2me | Theorems.hex_b6.hex_65.Thm_GateSimultaneousDivisionDegree_main_claim
-- name    : GateSimultaneousDivisionDegree.main_claim
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:31:11.003133+00:00
-- url     : https://prove2.me/theorems/b6653b69-6122-573b-b5bb-b0c4142b81e0
-- title:
--   Termwise degree bounds for simultaneous circuit perturbations
-- statement:
--   Let C be a division-free arithmetic circuit over F₂ represented by a topologically ordered DAG of N gates, with input variables x₁,…,xₙ and certificate variables y₁,…,yₘ. For each i, bᵢ and Qᵢ are supplied input polynomials in the original x-variables; substitute yᵢ ↦ yᵢ+bᵢQᵢ. Give each x-variable weight 1 and yᵢ weight max(1, deg(bᵢQᵢ)), where deg is ordinary total degree in x. Define D(g) recursively by input weights, constants 0, maximum at addition, and sum at multiplication. The target connects every recorded original gate value f_g to the source-DAG evaluation, and every shifted value f′_g to the MvPolynomial.eval₂ substitution yᵢ ↦ yᵢ+bᵢQᵢ of f_g. One topologically ordered output DAG contains the original circuit, supplied bᵢ/Qᵢ polynomial input nodes, each bᵢQᵢ and shifted input, a shifted copy f′_g for every source gate, and every quotient H_{g,i}. At each gate f′_g+f_g=Σᵢ bᵢH_{g,i}, each individual bᵢH_{g,i} has weighted polynomial degree at most D(g), and H_{g,i}=0 when bᵢQᵢ=0. The constructed DAG has at most 2N+5m+3mN nodes, including original gates, bᵢ/Qᵢ leaves, one multiplication and one addition per shifted certificate input, at most N shifted-copy nodes, and at most one quotient addition per constraint at an addition gate or two products plus one addition per constraint at a multiplication gate. Tests for zero perturbations are construction-time preprocessing and are not counted as DAG nodes; the supplied polynomial inputs' internal circuits are not counted.
-- source:
--   P06 candidate event P06:355; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_37.hex_3b.Def_GateSimultaneousDivisionDegree

theorem GateSimultaneousDivisionDegree.main_claim : GateSimultaneousDivisionDegree.MainClaim := by sorry
